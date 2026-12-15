# Publishing

The version-controlled wiki source is `docs/wiki/`. The GitHub Actions workflow `publish-wiki.yml` follows the publication method of lean-BANANA. It synchronizes the first-page README as Home and publishes the remaining pages and sidebar.

On a newly created repository, the owner must enable Wikis (if disabled) and create the first Home page in the Wiki tab before GitHub exposes the separate `.wiki.git` repository. Then run the Publish Gowers wiki workflow or push a change to the wiki sources. The workflow checks initialization and verifies the published page names. The source files are authoritative; edits to the hosted Wiki may be overwritten.

The wiki is included in the repository and source archive even before GitHub's hosted Wiki has been initialized.
